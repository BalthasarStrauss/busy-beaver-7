(* SBC7_5932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5932_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LB0LF_1RA0LD_1LD0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_0RB0RF_1LA0RD_1RD0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5932_01 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LE0LD_0RF0RG_1LA0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5932_02 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LA0LD_0RF0LA_1LA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5932_03 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LA0LD_0RF0LA_1LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5932_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LA0LF_0RF0LA_1LA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5932_05 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LA0LF_0RF0LA_1LA1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5932_06 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LF_0LC---_1LC1RG_0RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5932_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LG_0RF1LA_---1LB_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5932_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LG_0RF1LA_---1LD_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5932_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC1RF_0LC---_1LD0RG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5932_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0LB0LF_1LA0LF_1LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0RB0RF_1RA0RF_1RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5932_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB1RD_0LE1LD_1RE1RF_0RG0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5932_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB1RD_0LE1LD_1RE1RF_1RG0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_5932_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RG1LD_0LE0RA_1RF1LD_0LF0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5932_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_---0LD_1RA1LE_0LF0LB_0RA0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
