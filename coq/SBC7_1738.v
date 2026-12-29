(* SBC7_1738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1738_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE0RF_1RF1LE_1RA1RC_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1738_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1LB_0RF1RA_1RG0LC_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1738_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1LB_1RF1RA_1RG1RE_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1738_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1LD_0RF1RF_1RA0RE_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1738_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1LD_0RF1RF_1RA0RE_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1738_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1RF_1RF0RG_1RA0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1738_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_1RE1RF_1RF1RE_1RA0RD_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1738_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0LE0RA_1RF1LD_0RC0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1738_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0LE0RA_1RF1LD_0RC1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1738_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0LE0RA_1RF1LD_0RC1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1738_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1738_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1738_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1738_13 : ~halts (TM_from_str "1RB0LC_0LA0LA_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1738_14 : ~halts (TM_from_str "1RB0LC_0LA0LA_1RD0LG_0RE---_0RF0RD_1LB1RC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
