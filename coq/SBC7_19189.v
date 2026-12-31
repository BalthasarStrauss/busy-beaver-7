(* SBC7_19189.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19189) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_00 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD1RB_1LE0RF_1LC0LE_1RA1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_01 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD1RB_1LE0RF_1LC0LE_1RA1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_02 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD1RF_1LE0RF_1LC0LE_1RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19189_03 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_0RE1LF_1LF0RA_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_04 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD1LE_1LB1RF_0LF0RA_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_05 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD1LE_1LE1RF_0LF0RA_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19189_06 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0RE_0LE1RA_1RA0LF_1LD0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19189_07 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0LA_1LE0LA_1LE1LF_1LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_0LD0RA_1RE0RA_1RE1RF_1RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19189_08 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD1LC_1LE0LA_1LE1LF_1LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_0LD1RC_1RE0RA_1RE1RF_1RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LC0LD_0LE1RB_1RF1LD_0RA0RF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_10 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19189_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1LF_0LE0LD_1RF1LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1RF_0RE0RD_1LF1RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RA_0LE0RF_1RB1LD_0RB0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_13 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RA_0LE0RF_1RB1LD_0RB0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19189_14 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RA_0LE0RF_1RB1LD_0RB0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
