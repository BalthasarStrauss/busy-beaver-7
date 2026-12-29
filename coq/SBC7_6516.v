(* SBC7_6516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6516_00 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LD_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6516_01 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LF_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6516_02 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6516_03 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1RD_1LE---_1RB0LF_1LE1LF_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_6516_04 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0LD_1LE0RC_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0RD_1RE0LC_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_6516_05 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0LD_1LE0RG_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0RD_1RE0LG_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_6516_06 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0LD_1LE1LF_0RD0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0RD_1RE1RF_0LD0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6516_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1RD_1LE0RF_1RA0LF_0LD0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6516_08 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1RD_1LE1LE_1RA0LF_0LD0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6516_09 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1RD_1LE1RB_1RA0LF_0LD0RD_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6516_10 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1RD_1RE1LF_0LD0LG_1RA0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6516_11 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LD1RD_1LE0RF_1RA1RD_1LB0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6516_12 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LE1LD_1LC---_1RF0LA_0RA0LB_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RE1RD_1RC---_1LF0RA_0LA0RB_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6516_13 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF0RD_1RE0LC_0RB0RA_1LD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RF0LD_1LE0RC_0LB0LA_1RD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6516_14 : ~halts (TM_from_str "1RB0RG_0LC0RD_0LF0RD_1RE1LB_1LB0RA_1LD0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LD_0RF0LD_1LE1RB_1RB0LA_1RD0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
