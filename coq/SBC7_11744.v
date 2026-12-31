(* SBC7_11744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11744_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_0RG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11744_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_1LD0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_11744_02 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_1LD0RG_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11744_03 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RA0LB_1RF---_1LD0RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11744_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RB0LB_1RF---_0RG0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11744_05 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RB0LB_1RF---_1LD0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11744_06 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RB0LB_1RF---_1LD0RG_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11744_07 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RB0LB_1RF---_1LD0RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_11744_08 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RB0LB_1RF---_1LD0RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=010 d1a=- *)
Lemma sbc7_11744_09 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD0LC_1RE1LB_1LG1RF_0RC0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11744_10 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LE1LD_1LC0RA_1RD0LF_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LE_1RE1RD_1RC0LA_1LD0RF_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11744_11 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA0LD_1RF1LG_0RC0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11744_12 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LF_1RF1LG_0RC0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11744_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1LE1RC_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_11744_14 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RA0LD_1LA1LG_0RF---_1LE1RC_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.
