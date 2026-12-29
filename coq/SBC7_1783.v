(* SBC7_1783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1783_00 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_0RE1LG_0RF0RD_1LC1RC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1783_01 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_1RE---_0RF0LG_1LB1RC_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1783_02 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_1RE---_0RF1LG_1LB1RC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1783_03 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_1RE---_0RF1LG_1LB1RC_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1783_04 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_1RE0RG_0RF0LD_1LB1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1783_05 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LB_1RE0RG_0RF1LD_1LB1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1783_06 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LD_0RE0LG_1RF0LC_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1783_07 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LD_0RE0LG_1RF0RB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1783_08 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LD_0RE0LG_1RF1RB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1783_09 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1783_10 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1783_11 : ~halts (TM_from_str "1RB0LC_0LA1RB_1RD1RG_0RE---_0RF0RD_1RG1RC_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1783_12 : ~halts (TM_from_str "1RB0LC_0LA1RC_0LD0LG_1LA0RE_1RF---_1RD0RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_0RD0RG_1RA0LE_1LF---_1LD0LE_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1783_13 : ~halts (TM_from_str "1RB0LC_0LA1RC_1LD1LE_0RC0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_1RD1RE_0LC0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1783_14 : ~halts (TM_from_str "1RB0LC_0LA1RC_1LD1LE_1LA0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LC_1RD1RE_1RA0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
