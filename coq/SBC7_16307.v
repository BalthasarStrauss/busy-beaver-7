(* SBC7_16307.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16307) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16307_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RE_---0LA_1LF1LB_0LB0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LE_---0RA_1RF1RB_0RB0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_16307_01 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RG_1RE1LB_0LD0RG_0LD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LG_1LE1RB_0RD0LG_0RD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16307_02 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1LF_1LE1RE_0RG0LA_---0LE_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0LG_---0RE_1LF0RG_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0RG_---0LE_1RF0LG_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_04 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0LG_---0RE_1LF1LA_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0RG_---0LE_1RF1RA_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_05 : ~halts (TM_from_str "1RB1LE_1RC0LG_0LD0LG_---0RE_1LF1LB_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_0RD0RG_---0LE_1RF1RB_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_06 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_0RG0LA_0LB0LC_---0RA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_0LG0RA_0RB0RC_---0LA_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16307_07 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_0RG0LA_0LB1LC_---0RC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_0LG0RA_0RB1RC_---0LC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_08 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LF_0RG0LA_0LB1LC_---0RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RF_0LG0RA_0RB1RC_---0LD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_09 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_---0LA_1LF0RG_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_---0RA_1RF0LG_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_10 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_0LA0LA_0LF1LB_0RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_0RA0RA_0RF1RB_0LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16307_11 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0LG_0LA0LA_0LF1LB_1RC0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD0RG_0RA0RA_0RF1RB_1LC0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16307_12 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LC_0RB0RF_0LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16307_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LC_0RB1RF_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16307_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD0RA_---0LA_0LF0LC_0RB1RF_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
