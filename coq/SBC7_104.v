(* SBC7_104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_104_00 : ~halts (TM_from_str "1RB---_1LC1LC_1RC0RD_0RE1LC_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_104_01 : ~halts (TM_from_str "1RB---_1LC1LC_1RE0LD_0LB1RB_1RG0RF_0RE0RA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_104_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD0RG_0LB0LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD0LG_0RB0RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_104_03 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD1LC_0LB1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD1RC_0RB1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_104_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0LD_1RE1LB_0RF0LG_0LA0RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0RD_1LE1RB_0LF0RG_0RA0LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_104_05 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RD_1RF0RB_1RF1LG_0RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LD_1LF0LB_1LF1RG_0LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_104_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_104_07 : ~halts (TM_from_str "1RB---_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_104_08 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_0LG0RE_1LC0RC_1RG1LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF1RA_0RG0LE_1RC0LC_1LG1RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_104_09 : ~halts (TM_from_str "1RB---_1LC1LD_0RE0RD_1LG1RC_1LF1LA_1RB0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LE0LD_1RG1LC_1RF1RA_1LB0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_104_10 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_0LE1RG_1RF1RB_0LG0RA_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_104_11 : ~halts (TM_from_str "1RB---_1LC1LD_0RF1LA_1LE0LD_1RF0RC_1LE0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_104_12 : ~halts (TM_from_str "1RB---_1LC1LD_1LA1RB_0LF0RE_1LG1RF_0RE0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA1LB_0RF0LE_1RG1LF_0LE0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_104_13 : ~halts (TM_from_str "1RB---_1LC1LD_1RB0LB_0RG1RE_1LE0RF_1RD1RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_104_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_0LE0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
