(* SBC7_13675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD0LG_0RE0LF_1LF1RA_0LC---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13675_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1RD1RD_0RE1LF_1LF1RA_0LA---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RF_1RE0LE_1LE0LA_0RG---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_13675_03 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD0RD_1LE0LF_0RB1LB_1LG0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_13675_04 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RF_0RE1LG_1LF---_1RA0RB_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_13675_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RG_1RE1LF_0LD---_0LA1LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_13675_06 : ~halts (TM_from_str "1RB0LD_0RC1RA_1RD1RG_1RE1LF_1LB---_0LA1LC_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;0] [1] [1;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13675_07 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD---_0RE0LB_1RF0RC_1LG1RD_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13675_08 : ~halts (TM_from_str "1RB0LD_0RC1RB_0LD1RA_0RE1LD_1LF1RF_0LA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13675_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_0RD0RA_1RE0LG_1LF---_1LA1RA_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13675_10 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0LE_0LE---_0RA1LF_0LG0LA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0RE_0RE---_0LA1RF_0RG0RA_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0LE_0LE0LG_0RG1LF_0LA1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0RE_0RE0RG_0LG1RF_0RA1RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_12 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RD_0LE0LG_1RF1LC_0LB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LD_0RE0RG_1LF1RC_0RB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_13 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RF_1LE0LB_1RF1RA_---0RG_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13675_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE0RA_1LA1LF_0LA0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE0LA_1RA1RF_0RA0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
