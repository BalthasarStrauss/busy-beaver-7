(* SBC7_3636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3636_00 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD0RF_1LA1LA_1LB0RB_1RG---_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_01 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LD_1RF0LB_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_02 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LD_1RF0LD_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3636_03 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LD_1RF0RG_1RA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_04 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LD_1RF1RA_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_05 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_06 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1LB0LE_1RF0LB_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3636_07 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RF_1LB0LE_0RC0LB_1RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010 d1=011 d1a=- *)
Lemma sbc7_3636_08 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1RG_1LE0LD_1RA0RF_1RG0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3636_09 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0LD_0LF0RA_0RC---_1RB1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0RD_0RF0LA_0LC---_1LB1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3636_10 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RE_1LB0LD_1RF0RG_1RA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3636_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LE_1LA0LA_1LF0RG_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RE_1RA0RA_1RF0LG_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3636_12 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LE_1LG0LA_1LF0RG_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RE_1RG0RA_1RF0LG_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3636_13 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LA0LA_1LF0RA_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RA0RA_1RF0LA_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3636_14 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LA0LA_1LF0RG_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RA0RA_1RF0LG_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.
