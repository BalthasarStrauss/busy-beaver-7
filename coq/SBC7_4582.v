(* SBC7_4582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4582_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4582_01 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4582_02 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4582_03 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4582_04 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4582_05 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA0RF_0RE1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4582_06 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE0LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4582_07 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE0LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4582_08 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4582_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4582_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE0LB_1RA1RF_0RE1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_4582_11 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RB1LD_1RE1RF_1RA1RF_0RE1LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4582_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RE0LD_1LB0RC_1RF---_1RD1RE_1LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4582_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1RD_1LE0LG_1RB0LF_1LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_---1LD_1RE0RG_1LB0RF_1RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4582_14 : ~halts (TM_from_str "1RB0RA_0LC0RA_---1RD_1LE0LG_1RB0LF_1LD0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LA_---1LD_1RE0RG_1LB0RF_1RD0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
