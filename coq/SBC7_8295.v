(* SBC7_8295.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8295) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_8295_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RF_1RE0LA_1RA0LF_1RG0LD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8295_01 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RG_1RE0LD_0LA0RF_1RC0RE_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8295_02 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_0RE0RG_1LF0LE_0LA0LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8295_03 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_0RE0RG_1LF0LE_0LA0LE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8295_04 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LD_0RE0RG_1LF0LE_0LA0RC_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8295_05 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0LE_0LC1LB_0LA1RF_0RG1LD_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC---_1LD0RE_0RC1RB_0RA1LF_0LG1RD_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_8295_06 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RB_0RE0LG_1LF0LE_0LA0LA_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8295_07 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RB_0RE0RG_1LF0LE_0LA0LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8295_08 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8295_09 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RE_0LA1LD_0RC0RF_1RG0RC_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8295_10 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RE_0LA1LD_0RC0RF_1RG0RC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8295_11 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1LC0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8295_12 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1LC1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8295_13 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1RD1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8295_14 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LA1RE_0LF0RC_0RD1RG_1RG1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
