(* SBC7_574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_00 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0RE_0RF0LF_0LA1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_01 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0RE_0RF0LF_0LA1RG_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_02 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0RE_0RF0LF_0LA1RG_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_03 : ~halts (TM_from_str "1RB---_1LB0RC_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_04 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_0LF1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_05 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_0LF1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_06 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_0RB1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_07 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_0RB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_08 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_1LB1RG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_574_09 : ~halts (TM_from_str "1RB---_1LB0RC_1RF1RD_1LE0LC_1RB0LD_1LB1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_574_10 : ~halts (TM_from_str "1RB---_1LB0RC_1RG1LD_0LE1LE_0LF0RA_1LC0LE_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LG1RD_0RE1RE_0RF0LA_1RC0RE_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_11 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_0RE0LF_1LF0RF_0LG1LA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1RC_0RD0LE_0LE0RF_1RF0LF_0RG1RA_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_574_12 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1LE0RA_0LF1RG_1RA1LC_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_13 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_574_14 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE0LE_0RF0LE_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
