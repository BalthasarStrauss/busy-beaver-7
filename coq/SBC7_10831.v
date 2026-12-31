(* SBC7_10831.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10831) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10831_00 : ~halts (TM_from_str "1RB1RC_0LC---_0RA1RD_0LE1LG_1RE1LF_1LD0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0LA1LD_0RE1RG_1LE1RF_1RD0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10831_01 : ~halts (TM_from_str "1RB1RC_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10831_02 : ~halts (TM_from_str "1RB1RC_0LC---_0RF0LD_1RE1LG_0LA0LE_0RG1LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_0LF0RD_1LE1RG_0RA0RE_0LG1RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10831_03 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0LG_1RF1LD_0RA0LF_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10831_04 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1RD_0LE0LG_1RF1LD_0RA0LF_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10831_05 : ~halts (TM_from_str "1RB1RC_0LC---_1LD0RB_1RE0LG_1RG0RF_0RE0LC_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10831_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0LD_0RC1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10831_07 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0LD_1RE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_08 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_09 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_10 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_11 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_12 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_13 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_10831_14 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_1LG0LB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_1RG0RB_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
