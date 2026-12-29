(* SBC7_401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_401_00 : ~halts (TM_from_str "1RB---_0LC1RC_0LD1LD_1LE0RF_1LF0LB_1RG0LD_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_0RD1RD_1RE0LF_1RF0RB_1LG0RD_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_401_01 : ~halts (TM_from_str "1RB---_0LC1RC_0LG0LD_0RE0LA_0RF0RD_1RC1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_401_02 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_0LB1LC_1LD1RF_0RG0RE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_401_03 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1LD_1LA0LE_1LB0LC_1RG1RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_401_04 : ~halts (TM_from_str "1RB---_0LC1RD_0LG0LD_0RE1LF_1RF0RD_1RC0RG_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_401_05 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_401_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LA1LD_0RE0LG_1RF0RD_1RG0RC_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_401_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RB_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011011 d1a=- *)
Lemma sbc7_401_08 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_0RE0LF_1RG1RA_0LC0RF_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_09 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LC_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_10 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LC_1LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_11 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LD_0LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_12 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LD_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_13 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LF_1LB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_401_14 : ~halts (TM_from_str "1RB---_0LC1RD_1RE0LD_1LB0RG_1RF1LG_0RG1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
