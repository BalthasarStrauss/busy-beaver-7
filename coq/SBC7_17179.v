(* SBC7_17179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17179_00 : ~halts (TM_from_str "1RB1RF_1LC0LB_0LD1RC_1RG1LE_---1LF_1LB0RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_0RD1LC_1LG1RE_---1RF_1RB0LA_1RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17179_01 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_0LG0RE_1LB1RF_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17179_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LB_1LA0RE_1LE1RF_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17179_03 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RE1LD_0LB0LB_1RA0RE_---0RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17179_04 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RA1LD_1LE---_1LB0RG_1RE0RA_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17179_05 : ~halts (TM_from_str "1RB1RF_1LC0LD_---0LD_1RE0RF_1LD1RG_0LB1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17179_06 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0LC_0LE1LD_1LC0RC_1RG---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17179_07 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RA0RD_---0RE_0LF0RB_1LG1RB_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17179_08 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RB1LD_0LE0RG_1RF1LB_0RA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0LB1RD_0RE0LG_1LF1RB_0LA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17179_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_0RB1LD_0LE0RG_1RF1LB_0RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_0LB1RD_0RE0LG_1LF1RB_0LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17179_10 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LE1LA_0LG0LE_1RC0LB_1RC0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RE1RA_0RG0RE_1LC0RB_1LC0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17179_11 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LG1LA_0LB1LE_0RA---_1LB0RG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1RG1RA_0RB1RE_0LA---_1RB0LG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_17179_12 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RD1LD_0LE1RE_1LF1LG_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LD1RD_0RE1LE_1RF1RG_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17179_13 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RF1LD_1LE1RE_1LF1LG_1RB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LF1RD_1RE1LE_1RF1RG_1LB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17179_14 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RG1LD_1LE0RC_1LF1LF_0LB0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RD_1LG1RD_1RE0LC_1RF1RF_0RB0LA_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
