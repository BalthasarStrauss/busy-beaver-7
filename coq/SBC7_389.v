(* SBC7_389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_389_00 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE0LA_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_389_01 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE0LE_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_389_02 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE1LB_0RF0RD_1RC1RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_389_03 : ~halts (TM_from_str "1RB---_0LC0LA_0LG0LD_0RE1RC_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_389_04 : ~halts (TM_from_str "1RB---_0LC0LA_1LE0LD_1LB0RF_1RD0LC_1RG0RE_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_389_05 : ~halts (TM_from_str "1RB---_0LC0LA_1RA1LD_1RE0LG_1LF1RE_0RB0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_389_06 : ~halts (TM_from_str "1RB---_0LC0LB_0LG1RD_0RE---_0RF1LA_1LB0RC_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RB_0RG1LD_0LE---_0LF1RA_1RB0LC_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_389_07 : ~halts (TM_from_str "1RB---_0LC0LB_0RF1RD_0RE1LA_1LF1RC_0LG0RD_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_389_08 : ~halts (TM_from_str "1RB---_0LC0LC_0RF0LD_0LE1LA_1RC1LF_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0LF0RD_0RE1RA_1LC1RF_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_389_09 : ~halts (TM_from_str "1RB---_0LC0LC_1LD0RC_1RE0LB_0RF0RE_1RG0LB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_389_10 : ~halts (TM_from_str "1RB---_0LC0LC_1LD0RC_1RE0LB_1RF0RE_1RG0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_389_11 : ~halts (TM_from_str "1RB---_0LC0LC_1LE0LD_0RC1LB_1RF1LE_1RA1RG_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_389_12 : ~halts (TM_from_str "1RB---_0LC0LC_1LE0RD_1LE0RA_1RF0LB_1RG0RF_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_389_13 : ~halts (TM_from_str "1RB---_0LC0LC_1RE1LD_1LB1RD_0RF1RG_0LA0RE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_389_14 : ~halts (TM_from_str "1RB---_0LC0LC_1RE1LD_1LB1RD_0RF1RG_1LA0RE_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
