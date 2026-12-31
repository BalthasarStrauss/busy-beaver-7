(* SBC7_18888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_00 : ~halts (TM_from_str "1RB0RC_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_01 : ~halts (TM_from_str "1RB0RC_0LA0RC_1RD0LE_1LC0LF_1LD1LG_0LC1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LC_1LD0RE_1RC0RF_1RD1RG_0RC1LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_02 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD0LF_1LE0RE_1LA1RC_1LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_0LD0RF_1RE0LE_1RA1LC_1RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18888_03 : ~halts (TM_from_str "1RB0RC_0LA0RD_0RD0RG_1LE1RF_0LF1LD_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18888_04 : ~halts (TM_from_str "1RB0RC_0LA0RD_1LA0RE_1LE1LG_0LF0LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LD_1RA0LE_1RE1RG_0RF0RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_05 : ~halts (TM_from_str "1RB0RC_0LA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18888_06 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD---_0LE1RD_1RF0RG_1RA0RE_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_07 : ~halts (TM_from_str "1RB0RC_0LA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18888_08 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE0RB_0RF1LE_1RG0LC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_09 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18888_10 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD---_1LE1RF_0LF0RB_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18888_11 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD0LG_1RE1LF_0RF---_1LC0RB_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LG_0RD0RG_1LE1RF_0LF---_1RC0LB_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18888_12 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LF_1LE0RF_1LC0LE_1LE1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD0RF_1RE0LF_1RC0RE_1RE1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00101 d1a=- *)
Lemma sbc7_18888_13 : ~halts (TM_from_str "1RB0RC_0LA1LB_1LD0RG_1LE1RF_1RD0LC_---1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1;1] [1] [0;0;1;1;1] [0;0;1;0;1] [1;1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18888_14 : ~halts (TM_from_str "1RB0RC_0LA1LC_1LD0RF_0LE0RB_1RF1LD_0RG1RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
