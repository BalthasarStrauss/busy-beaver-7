(* SBC7_7767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7767_00 : ~halts (TM_from_str "1RB1LC_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7767_01 : ~halts (TM_from_str "1RB1LC_1LC0LA_0LD0LB_1LE0RD_0RF---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0RD0RB_1RE0LD_0LF---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7767_02 : ~halts (TM_from_str "1RB1LC_1LC0LA_1LD0LB_1LE0RF_0RD---_0RG1RF_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_1RD0RB_1RE0LF_0LD---_0LG1LF_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7767_03 : ~halts (TM_from_str "1RB1LC_1LC0LA_1LE0LD_0RA0RG_0LF---_1RG1LC_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7767_04 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0LD_1LE0LG_1RB0RB_1RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7767_05 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0LD_1LE1RA_1RB0RB_1RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7767_06 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0LD_1LE1RE_1RB0RB_1RE0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_7767_07 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LE0RD_0LB0RD_1RF1LG_1RA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RB_1RE0LD_0RB0LD_1LF1RG_1LA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7767_08 : ~halts (TM_from_str "1RB1LC_1LC0LB_1RE0LD_1LB1RF_0LA0RD_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RB_1LE0RD_1RB1LF_0RA0LD_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_7767_09 : ~halts (TM_from_str "1RB1LC_1LC0LC_0RF1LD_1LE---_1LB0RG_0RF1RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_7767_10 : ~halts (TM_from_str "1RB1LC_1LC0LD_0LD0RC_1LE0LD_1LF---_1RG1LB_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RD_0RD0LC_1RE0RD_1RF---_1LG1RB_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7767_11 : ~halts (TM_from_str "1RB1LC_1LC0LD_1RD0LB_1LG0RE_1RF1RA_0RD0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7767_12 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_0LC0RF_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7767_13 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_0LD0RF_1RG---_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7767_14 : ~halts (TM_from_str "1RB1LC_1LC0LE_0LD0RA_1RA0LA_0LD0RF_1RG---_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
