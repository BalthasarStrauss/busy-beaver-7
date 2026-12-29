(* SBC7_1748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1748_00 : ~halts (TM_from_str "1RB0LC_0LA0RB_1RD1LD_0RE0LG_1RF0LC_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1748_01 : ~halts (TM_from_str "1RB0LC_0LA0RB_1RD1LD_0RE0LG_1RF0RB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_1748_02 : ~halts (TM_from_str "1RB0LC_0LA0RB_1RD1LD_0RE0LG_1RF1RB_1RA0RD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1748_03 : ~halts (TM_from_str "1RB0LC_0LA0RB_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1748_04 : ~halts (TM_from_str "1RB0LC_0LA0RB_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1748_05 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_06 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LG_1RE0RA_1RF---_1RA1LF_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_07 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LG_1RE0RA_1RF---_1RA1RC_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1748_08 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_0LG0RF_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_0RG0LF_0LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_09 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_1LA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_1RA0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_10 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_11 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_1LA1RG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_1RA1LG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1748_12 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_1LG0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_1RG0LF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1748_13 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF---_1LG0RF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF---_1RG0LF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1748_14 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF1RG_1LA0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF1LG_1RA0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
