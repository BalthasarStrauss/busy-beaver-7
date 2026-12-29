(* SBC7_2486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2486_00 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LF0RD_1RE1LG_1LF0RA_1LA0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_0RF0LD_1LE1RG_1RF0LA_1RA0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_2486_01 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LG1RD_0LE---_0RF0RE_1LB1RG_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_02 : ~halts (TM_from_str "1RB0LD_0LC0RA_0RE1RD_1LB1RC_0LF0RG_1RG---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_03 : ~halts (TM_from_str "1RB0LD_0LC0RA_0RE1RD_1LB1RC_1LF0RG_1RF0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_2486_04 : ~halts (TM_from_str "1RB0LD_0LC0RA_1LD0RC_1LE1RA_0RD0LF_1LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LA_1RD0LC_1RE1LA_0LD0RF_1RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_2486_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RD1LB_0LE0RE_0RG1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_2486_06 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RD1LB_0LE0RF_0RG1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_07 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB0RG_0RF0LD_1LB1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_08 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD0LF_---0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_09 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD0LF_0RD0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_10 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD0LF_0RG0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_11 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_12 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD1LF_---0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_13 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RC_0RD1LF_0RD0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2486_14 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD---_0RG0LA_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
