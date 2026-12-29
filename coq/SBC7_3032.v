(* SBC7_3032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3032_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1LC0RE_0LC---_0RB1RG_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3032_01 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1LC0RE_0LF---_1LA1RG_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_02 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RG_0LF0RE_0LC---_0RC1RB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_03 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RG_0LF0RE_0LC---_1RA1RB_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_04 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LA1RG_0LF0RE_0LC---_1RA1RB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3032_05 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RG_1LE1RD_1RF0LD_---0RB_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3032_06 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RA_0RG0RE_1LF---_0LA1RC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3032_07 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RA_0RG0RE_1LF---_0LA1RF_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_08 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_0RG1RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_09 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RA1RB_0RE0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_10 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RA1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_11 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RA1RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3032_12 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RF_0LE1LA_1RG1RB_0RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3032_13 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1RG_1LF0RE_1LF0RB_0LA1RD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3032_14 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LC1LD_1LF0LE_0RD0RA_1LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LD_1RC1RD_1RF0RE_0LD0LA_1RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
