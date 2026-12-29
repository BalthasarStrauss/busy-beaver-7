(* SBC7_1939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1939_00 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1LA_1LA1RA_---0LF_0LA0RG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1939_01 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RF_1LA1RA_---0LF_0LA0RG_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1939_02 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RF_1LA1RA_0LF0RB_0LA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1939_03 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RF_1LA1RA_0RG0LF_0LA0RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1939_04 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RF_1LA1RA_1RE0LF_0LA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1939_05 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RF_1LE1RG_0LF0RF_0LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1939_06 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RG_1RE1RC_0LF0RB_0LA1LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1939_07 : ~halts (TM_from_str "1RB0LC_0RC1LE_0RD1RG_1RE1RC_0LF0RB_0LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1939_08 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1LA0LG_1LC1RF_0RD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1RA0RG_1RC1LF_0LD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1939_09 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1LA1LG_1LC1RF_0RD0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1RA1RG_1RC1LF_0LD0LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1939_10 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LB1LD_1LA1LG_1LC1RF_0RD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RB1RD_1RA1RG_1RC1LF_0LD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1939_11 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1939_12 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1939_13 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1939_14 : ~halts (TM_from_str "1RB0LC_0RC1LE_1LC1RD_0RA0LB_0LD0LF_0LG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RE_1RC1LD_0LA0RB_0RD0RF_0RG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
