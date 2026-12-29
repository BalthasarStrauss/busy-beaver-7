(* SBC7_822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_822_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_822_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LA0RE_1RF1RA_0RD0RF_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_822_02 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_1RF0LD_1RB0RA_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_822_03 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_1RF0LD_1RB0RA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_822_04 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0LF0RE_1RF0LD_1RB0RF_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_822_05 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_0RC0RE_1RF1RA_1RB0RF_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_822_06 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF1RA_1RD0RA_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_822_07 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF1RC_0LE0RA_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_822_08 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LC0RE_1RF1RF_1RD0RA_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_822_09 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LC_0LE0RG_1LA1LF_1LD0LG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RC_0RE0LG_1RA1RF_1RD0RG_1LB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_822_10 : ~halts (TM_from_str "1RB---_1LC1LG_1RD1LB_1RE1RD_0RF0RG_0LA0RD_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_822_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1RD_0RF0RE_0LE1LF_1LA1RC_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_822_12 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1LD_0LE1LA_0LC1LB_1LB0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LF1RD_0RE1RA_0RC1RB_1RB0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_822_13 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1LD_0LE1LA_0LC1LB_1LE0RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LF1RD_0RE1RA_0RC1RB_1RE0LG_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_822_14 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1LD_0RE0LG_0RF0LE_0LB0RA_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
