(* SBC7_15589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15589_00 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LA1LE_0LA1RB_1LE1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RA1RE_0RA1LB_1RE1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LA1LF_0LA1LB_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RA1RF_0RA1RB_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LA1LF_0LA1RB_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RA1RF_0RA1LB_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_03 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LA1RE_0LA1LB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RA1LE_0RA1RB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15589_04 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RE_0LE1RG_1LA0RD_0RC---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LE_0RE1LG_1RA0LD_0LC---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_05 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD1LE_0LA0RG_1RF---_0LF0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD1RE_0RA0LG_1LF---_0RF0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_06 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD1LE_0LA1RG_0RB0LD_0RC1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD1RE_0RA1LG_0LB0RD_0LC1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15589_07 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD0RA_0LA0LE_1RA1LD_1RG---_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD0LA_0RA0RE_1LA1RD_1LG---_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15589_08 : ~halts (TM_from_str "1RB1LC_0RC1RF_1RD0RA_0LA0LE_1RA1LD_1RG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LF_1LD0LA_0RA0RE_1LA1RD_1LG---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15589_09 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE0RD_1RF0LE_1LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15589_10 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RD_1RF0LA_1LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15589_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0LA_1RE1RD_1RF0LA_1LE0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_12 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_13 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1RB_0RE0LF_1LF0LG_0LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1LB_0LE0RF_1RF0RG_0RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15589_14 : ~halts (TM_from_str "1RB1LC_0RC1RG_0LD1RB_0RE0LF_1LF0RC_0LA---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1LG_0RD1LB_0LE0RF_1RF0LC_0RA---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
