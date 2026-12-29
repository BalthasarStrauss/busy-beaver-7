(* SBC7_1109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1109_00 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LD1LC_1RD1RE_0RA1RF_1LG1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1109_01 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LE1LD_1LB0LG_0RF---_1LA0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_0RE1RD_1RB0RG_0LF---_1RA0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1109_02 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LE1LD_1LB0LG_0RF---_1LA1LG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_0RE1RD_1RB0RG_0LF---_1RA1RG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_1109_03 : ~halts (TM_from_str "1RB0LA_0LC0RG_0RB0RD_1RE---_1LF1RA_1LA0LG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1109_04 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LE_1RF---_1LA0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RE_1LF---_1RA0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1109_05 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LE_1RF---_1LA1LG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RE_1LF---_1RA1RG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1109_06 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LG_0RF---_1LA0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RG_0LF---_1RA0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1109_07 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LG_1RF---_1LA0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RG_1LF---_1RA0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1109_08 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LG_1RF---_1LA1LG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RG_1LF---_1RA1RG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=1 *)
Lemma sbc7_1109_09 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD1LB_1RE---_1RF0RD_1LA1RG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=1 *)
Lemma sbc7_1109_10 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD1LB_1RE---_1RF1LF_1LA1RG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1109_11 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1RD_1LD0RE_0RB0LF_1LA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1109_12 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1RD_1LD0RE_0RB0LF_1LA1LC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1109_13 : ~halts (TM_from_str "1RB0LA_0LC1LA_---1LD_0LE0LB_1RF0RD_1RG0LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RA_---1RD_0RE0RB_1LF0LD_1LG0RG_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1109_14 : ~halts (TM_from_str "1RB0LA_0LC1LA_---1LD_0LE0LB_1RF0RD_1RG1LG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RA_---1RD_0RE0RB_1LF0LD_1LG1RG_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
