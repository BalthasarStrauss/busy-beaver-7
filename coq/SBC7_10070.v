(* SBC7_10070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10070_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10070_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10070_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10070_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RG_0LB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LG_0RB1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10070_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RG_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LG_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_10070_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_0RE1RC_1LF1RB_0LG0RB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD---_1LE0RG_0LA1RC_0LB1LC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD---_1RE0LG_0RA1LC_0RB1RC_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0LG_1LE0RF_0LA1LC_0LB1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0RG_1RE0LF_0RA1RC_0RB1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10070_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RG_1LE0RA_0LF0LC_1RB0LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10070_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RG_1LE0RA_0LF1LE_1RB0LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LF_1LE1RC_0LA0RF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RF_1RE1LC_0RA0LF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LF_1LE1RC_0LA1RC_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RF_1RE1LC_0RA1LC_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA0RF_0LB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA0LF_0RB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10070_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA1RC_0LB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA1LC_0RB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
