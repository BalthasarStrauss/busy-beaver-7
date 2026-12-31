(* SBC7_19756.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19756) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_0LA1RF_0LF0RB_0RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_0RA1LF_0RF0LB_0LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19756_01 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RE_0LA0LG_1LC1RB_0LF1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LE_0RA0RG_1RC1LB_0RF1RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_02 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_0LA---_0LB1LB_0LG1RB_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LF_0RA---_0RB1RB_0RG1LB_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19756_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_0RA0LC_0LD0LD_1RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19756_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_0RA0LC_0LD1RB_1RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RG_0LA---_0LF0RB_0RC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LG_0RA---_0RF0LB_0LC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_19756_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1LF_1LA0LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1RF_1RA0RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [1] [1;0] [1] [0;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19756_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1LF_1LA1LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1RF_1RA1RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_08 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0LA0RG_1LC---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_09 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0LA0RG_1LE---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_10 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0RB0RG_1LC---_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19756_11 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0RB0RG_1LC---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_12 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0RB0RG_1LE---_0LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA0RE_0RB0RG_1LE---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19756_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0LA1RE_0LA0RG_0LA---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
