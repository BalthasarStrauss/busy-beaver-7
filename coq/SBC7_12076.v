(* SBC7_12076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12076_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RE1RB_1RC1LE_0LD1RF_0RG0RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12076_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LD0LC_1RE1LC_0LG0RA_---0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12076_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RB_1LB0RA_1RF1LG_---0RD_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LB_1RB0LA_1LF1RG_---0LD_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12076_03 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RB_1LB0RA_1RF1LG_---0RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LB_1RB0LA_1LF1RG_---0LD_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12076_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RB_1LB0RA_1RF1LG_---0RD_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LB_1RB0LA_1LF1RG_---0LD_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12076_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RD_0LG1LB_1RF0LB_1LF0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LD_0RG1RB_1LF0RB_1RF0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12076_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RD_1LG1LB_1RF0LB_1LF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LD_1RG1RB_1LF0RB_1RF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12076_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RD_1LG1LB_1RF0LB_1LF0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LD_1RG1RB_1LF0RB_1RF0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12076_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE1LD_1LE1LG_1RF0LB_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE1RD_1RE1RG_1LF0RB_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12076_09 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE1LD_1LE1LG_1RF0LB_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE1RD_1RE1RG_1LF0RB_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12076_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LF0RB_1LE---_1LC0RA_1RE0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RF0LB_1RE---_1RC0LA_1LE0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12076_11 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LF0RB_1LE---_1LC0RA_1RE0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RF0LB_1RE---_1RC0LA_1LE0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12076_12 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LF1RB_---1LE_1LC0RA_1RE0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RF1LB_---1RE_1RC0LA_1LE0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12076_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LG1LD_0LE1LG_0RF1LB_1LE0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RG1RD_0RE1RG_0LF1RB_1RE0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12076_14 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RA0RD_0LF0LE_1LD1RE_0RC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
