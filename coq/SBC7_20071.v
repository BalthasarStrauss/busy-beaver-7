(* SBC7_20071.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20071) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20071_00 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD0LG_1RF1LE_1LC0RC_0RE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0RD0RG_1LF1RE_1RC0LC_0LE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20071_01 : ~halts (TM_from_str "1RB1RC_0LA0LC_0LD1LG_1RF0RE_0RD---_1LA1RA_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20071_02 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0LG_1LE0RE_0LF1RB_1RC1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD0RG_1RE0LE_0RF1LB_1LC1RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20071_03 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD0RG_0LE1RG_1LF---_0LF1LB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_20071_04 : ~halts (TM_from_str "1RB1RC_0LA0LC_1LC1RD_1RF1LE_0LG0LD_0RC0RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RC_1RC1LD_1LF1RE_0RG0RD_0LC0LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_20071_05 : ~halts (TM_from_str "1RB1RC_0LA0LD_0RD0LF_1RE0RA_1LF1LG_0LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RD_0LD0RF_1LE0LA_1RF1RG_0RB1RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20071_06 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LB---_1RE0LE_0RF1RG_1LB0RE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20071_07 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LB---_1RE1LG_1RF1RA_0RE0RB_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [1] [1] [0] [1] [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_20071_08 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LB0RA_1LE1RE_1RF0LG_0RC0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_20071_09 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LB0RA_1LE1RE_1RF0LG_0RC1LA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20071_10 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD0RD_0LF0LE_0RF---_1RG1LC_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD0LD_0RF0RE_0LF---_1LG1RC_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20071_11 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD0LG_0LE0RC_0LA1LF_0RA1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD0RG_0RE0LC_0RA1RF_0LA1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_20071_12 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE1RF_0LF0LB_0RA1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD---_1RE1LF_0RF0RB_0LA1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G E [1] [1] [0;1] [1] [0;0;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20071_13 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0LB_1LE0RE_0LF0LG_1RC1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20071_14 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD0LB_1LE0RE_0LF1LG_0RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD0RB_1RE0LE_0RF1RG_0LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.
