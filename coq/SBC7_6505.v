(* SBC7_6505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_00 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_0RA1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_01 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_0RB1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_02 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_1LA1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_03 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_1LG1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6505_04 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_1RA1RA_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6505_05 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RA_1RF---_1RC1RA_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_06 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RF_1RF---_0LF1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6505_07 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LD1LC_1RE1RF_1RF---_1RB1RA_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6505_08 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LF0RD_1RE1LB_1LB0RA_1LD0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RC_0RF0LD_1LE1RB_1RB0LA_1RD0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6505_09 : ~halts (TM_from_str "1RB0RG_0LC0LC_0LF0RD_1RE1LB_1LF0RA_1LD0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RC_0RF0LD_1LE1RB_1RF0LA_1RD0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6505_10 : ~halts (TM_from_str "1RB0RG_0LC0LC_0RA1LD_0LE0LG_1LF---_1RA0RC_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6505_11 : ~halts (TM_from_str "1RB0RG_0LC0LC_0RA1LD_0LE0LG_1LF---_1RA0RC_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6505_12 : ~halts (TM_from_str "1RB0RG_0LC0LC_0RF1RD_0RE---_1LF1RC_1LA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6505_13 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LA1LD_1RE0LF_1RA1RD_1LD0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6505_14 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LA1LD_1RE0LF_1RA1RD_1RB0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
