(* SBC7_11222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11222_00 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RF1LD_0LE1LF_1LB0RE_0RG---_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11222_01 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11222_02 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_11222_03 : ~halts (TM_from_str "1RB1RD_0LC0RC_0RF0RD_0LE0RG_1RC1LD_1LD1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11222_04 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LA1RD_0RE0LF_0RF0RG_1LB1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11222_05 : ~halts (TM_from_str "1RB1RD_0LC0RC_1LF1RD_0RE1LE_1LA0RG_0LD---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11222_06 : ~halts (TM_from_str "1RB1RD_0LC0RD_0LE1RD_0RE0RC_1LF1RA_0LG---_1LD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11222_07 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA0RB_0RE1LF_1LB0RC_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA0LB_0LE1RF_1RB0LC_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11222_08 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA0RC_0RE0LF_1LB0RC_0LG1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA0LC_0LE0RF_1RB0LC_0RG1RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11222_09 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA0RC_0RE0LF_1LB0RC_1LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA0LC_0LE0RF_1RB0LC_1RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11222_10 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA0RC_0RE1LF_1LB1RB_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA0LC_0LE1RF_1RB1LB_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11222_11 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA1LA_0RE1LF_1LB0RC_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA1RA_0LE1RF_1RB0LC_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11222_12 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA1LD_0RE0LF_1LB0RC_0LG1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA1RD_0LE0RF_1RB0LC_0RG1RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11222_13 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA1LD_0RE0LF_1LB0RC_1LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA1RD_0LE0RF_1RB0LC_1RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11222_14 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RD0LD_0RE0LD_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
