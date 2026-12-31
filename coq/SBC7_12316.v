(* SBC7_12316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_00 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_01 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_02 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_03 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12316_04 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD0RA_1LE---_1RA0LF_1LC0RG_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12316_05 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD0RA_1RE---_1LF0LC_1RC0RB_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12316_06 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD0RE_1RE0LA_0RF---_1LG1RB_0LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_07 : ~halts (TM_from_str "1RB1RG_0RC1LG_0RD---_1LE1RG_0LF0RC_1RC1LA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_12316_08 : ~halts (TM_from_str "1RB1RG_0RC1LG_0RD0RB_1LE1RA_0LF---_0LA0LD_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_12316_09 : ~halts (TM_from_str "1RB1RG_0RC1LG_0RD0RB_1LE1RA_0LF---_0LA1LA_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_12316_10 : ~halts (TM_from_str "1RB1RG_0RC1LG_0RD0RB_1LE1RA_0LF0LD_0LA---_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_11 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD---_0RE0LA_0RA0LF_0LG0RD_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12316_12 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0LE_0LE0RD_0RA1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD0RE_0RE0LD_0LA1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12316_13 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0RA_0LE---_1LF0LC_1RC0RB_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12316_14 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RA_0LE0RF_1RF0LB_0RC---_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
