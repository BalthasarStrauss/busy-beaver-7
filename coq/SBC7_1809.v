(* SBC7_1809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1809_00 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA1RF_1RD0LC_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1809_01 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA1RF_1RD0LC_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1809_02 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA1RF_1RF0LC_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1809_03 : ~halts (TM_from_str "1RB0LC_0LC---_1LE1LD_0RA1RF_1RF0LC_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1809_04 : ~halts (TM_from_str "1RB0LC_0LC---_1LF0RD_0RE0LF_1LF1RG_0LG0RA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1809_05 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1LD_1RE0LG_0LA1RC_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1809_06 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1LD_1RE0LG_1LF1RC_1RA0RG_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1809_07 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_0RE1LG_1RC0RG_1RG0LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1809_08 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_1RE0RB_0RC0LG_0LD0RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_1809_09 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_1RE0RB_0RC0RE_0LD1LG_0RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1809_10 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_1RE0RB_0RC1LG_0LD0RA_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1809_11 : ~halts (TM_from_str "1RB0LC_0LC---_1LF1RD_1RE0RB_0RC1LG_0LD0RA_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1809_12 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0LD_0LE0RF_1RF1LE_0RG1LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1RG0RD_0RE0LF_1LF1RE_0LG1RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1809_13 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0LD_0RE1RC_1RF0RE_1RA0RC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1809_14 : ~halts (TM_from_str "1RB0LC_0LC---_1LG0LD_0RE1RC_1RF0RE_1RA1RD_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
