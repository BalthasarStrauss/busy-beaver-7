(* SBC7_4174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_00 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1LD1RF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_01 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF0LC_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF0LD_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_03 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF0LF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_04 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF1RF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF1RG_0LG0RA_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_06 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF1RG_0LG0RA_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_4174_07 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB0RD_0RE---_1RF1RG_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4174_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1LD1RF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_09 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF0LC_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_10 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF0LD_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF0LF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF1RF_0LG0RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4174_13 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF1RG_0LG0RA_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4174_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RC_0RE---_1RF1RG_0LG0RA_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;1;0] 15000%N. Qed.
