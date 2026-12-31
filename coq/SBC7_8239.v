(* SBC7_8239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8239_00 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0RA_0LE1RF_1RC1LG_0RG1RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8239_01 : ~halts (TM_from_str "1RB1LD_1LC---_1RD1RA_0RG1LE_0LF0LC_0RC0LD_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LD1LA_0LG1RE_0RF0RC_0LC0RD_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8239_02 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8239_03 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_8239_04 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1LE0LA_1LC0RF_0RG1RC_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1RE0RA_1RC0LF_0LG1LC_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8239_05 : ~halts (TM_from_str "1RB1LD_1LC---_1RE1RA_1LE0LD_1RF0RG_1LE0RC_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8239_06 : ~halts (TM_from_str "1RB1LD_1LC---_1RF1LD_1RA0LE_1LC1RG_1RE0RF_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8239_07 : ~halts (TM_from_str "1RB1LD_1LC---_1RG0RD_0LF1RE_0LA0LF_1RC1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_8239_08 : ~halts (TM_from_str "1RB1LD_1LC---_1RG1RA_1LF0RE_0RC0LD_1RG0LA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8239_09 : ~halts (TM_from_str "1RB1LD_1LC---_1RG1RA_1RF0LE_1LD0LF_0LA0RC_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8239_10 : ~halts (TM_from_str "1RB1LD_1LC---_1RG1RA_1RF0LE_1RF0LF_0LA0RC_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_8239_11 : ~halts (TM_from_str "1RB1LD_1LC---_1RG1RD_0LB0RE_1LF0RG_0LA0RF_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_8239_12 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LD0LB_1RE0LF_1RF0LF_1LG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RD0RB_1LE0RF_1LF0RF_1RG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8239_13 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LF1RB_0RE---_0LG0RC_1RD1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_0RF1LB_0LE---_0RG0LC_1LD1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8239_14 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0RA_1LE1LG_1RF0RE_0RB1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0LA_1RE1RG_1LF0LE_0LB1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.
