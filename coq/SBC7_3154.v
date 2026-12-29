(* SBC7_3154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3154_00 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RE1RD_0RE---_1LF0RA_0LG0RE_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG0LD_0LE0RE_1RF1LB_0RB---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1LG0RD_0RE0LE_1LF1RB_0LB---_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3154_02 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1LD_1RA0RC_---0LF_1LA1RF_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3154_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3154_04 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RA1RD_1LA1RF_0RD0LB_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3154_05 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RD1RC_1LA1RC_---0LF_1RC1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_0LD1LC_1RA1LC_---0RF_1LC1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3154_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0LD_1LB1LE_0RB0RF_---1RG_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3154_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RB_0RB1RG_0RF1RF_1LB---_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_09 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_10 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_11 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3154_12 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3154_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LF0RD_1RE---_1LF0RA_1LG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3154_14 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LG0RD_1RE---_1LF0RA_0LG0LC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
