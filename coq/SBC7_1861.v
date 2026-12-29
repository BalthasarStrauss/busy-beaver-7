(* SBC7_1861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1861_00 : ~halts (TM_from_str "1RB0LC_0LC1RB_1RE1LD_0LB1RA_0RF---_0RG0RE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1861_01 : ~halts (TM_from_str "1RB0LC_0LC1RC_0LA1RD_1RE---_1LF0RG_1LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1861_02 : ~halts (TM_from_str "1RB0LC_0LC1RC_0LG1RD_1RE---_1LF0RG_1LA1LE_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1861_03 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RD0LD_0RE0LA_1LB1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1861_04 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE0LD_1LA1LC_1RF1RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1861_05 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_0LB0LA_1RF1RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1861_06 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_0LB0LA_1RF1RG_1RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1861_07 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_0LE0LA_1RF1RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_1861_08 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_0LE0LA_1RF1RG_1RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1861_09 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_1LA0LA_1RF1RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1861_10 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_1LA0LA_1RF1RG_1RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1861_11 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_1RD0LA_1RF1RG_1RB0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1861_12 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RE1LD_1RD0LA_1RF1RG_1RB0RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1861_13 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RF1LD_1LE0LA_1RB0RF_1RE1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_1861_14 : ~halts (TM_from_str "1RB0LC_0LC1RC_1RF1LD_1LE0LA_1RB0RF_1RE1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
