(* SBC7_4586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4586_00 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LE0RD_1LB0RG_0LF---_1RG1RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4586_01 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LE0RD_1LB0RG_0LF---_1RG1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4586_02 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LE0RD_1LB0RG_1LF---_1RA0LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4586_03 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LE0RD_1LB0RG_1LF---_1RA1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_4586_04 : ~halts (TM_from_str "1RB0RA_0LC0RD_1LG0LD_0RE---_1RF1RC_0RB0RE_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4586_05 : ~halts (TM_from_str "1RB0RA_0LC0RD_1RG0RD_1LE0RG_0LF---_1LB0LG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4586_06 : ~halts (TM_from_str "1RB0RA_0LC0RE_0RA1RD_1LD0LE_1RA1LF_0RF0LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_4586_07 : ~halts (TM_from_str "1RB0RA_0LC0RE_0RG1RD_1LD0LE_1RA1LF_0RF0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_4586_08 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LB_1RB0LG_0RF---_0RA1RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RB_1LB0RG_0LF---_0LA1LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4586_09 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_1RB0LF_1LE1RA_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LB0RF_1RE1LA_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4586_10 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_1RB0LF_1LE1RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LB0RF_1RE1LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4586_11 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_1RB0LF_1LE1RA_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LB0RF_1RE1LA_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4586_12 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LC_1RB0LF_1LE1RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RC_1LB0RF_1RE1LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4586_13 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_0RC0LE_1RA1LF_0RF0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4586_14 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_1RA0LE_1RA1LF_0RF0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
