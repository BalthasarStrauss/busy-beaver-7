(* SBC7_11671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11671_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_0LA---_1LF1RD_1RC0LE_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11671_01 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_0RD0LE_1LF---_1RC1LD_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_11671_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1RA0LE_1RC0LF_1LE0LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_11671_03 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RA_1RA1LA_1RC0LF_1LE0LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11671_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RD_0RA0RD_0LF---_1LG1RF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11671_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RF_1RA1LF_0RF0LD_0LC0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11671_06 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0RF_1RA1LF_0RF1RB_0LC1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_07 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_0LC0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_0RC0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_0LC0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_0RC0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_0LC0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_0RC0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_1RD0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_1LD0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_11 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_1RD0LC_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_1LD0RC_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11671_12 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LA_1LA1LE_---0LF_1RD0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1RA_1RA1RE_---0RF_1LD0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_11671_13 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1LD_1RA0LF_0LD---_1RG1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11671_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RA_0LA0RF_1LD---_0RB0LC_0LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
