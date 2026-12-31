(* SBC7_14203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14203_00 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LA1RD_---0RE_1LC1RA_0RE1RC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14203_01 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LD0LD_1LE1LB_0RA1RC_0RG---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_0RD0RD_1RE1RB_0LA1LC_0LG---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14203_02 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LF1RD_0RB0LE_0LA0RD_1LD---_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_0RF1LD_0LB0RE_0RA0LD_1RD---_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14203_03 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RA0LD_0LE---_1LF0RC_0LC0LB_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_0LA0RD_0RE---_1RF0LC_0RC0RB_1LD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14203_04 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RA0LD_1LE---_1RF0LG_1LF0RG_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_0LA0RD_1RE---_1LF0RG_1RF0LG_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14203_05 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14203_06 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14203_07 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RC1RD_1LA0RE_0RB0LD_1LB---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14203_08 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RC1RD_1LA0RE_0RB1LA_1LB---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14203_09 : ~halts (TM_from_str "1RB0LF_1LC0LG_0RC1RD_1LA0RE_0RB1LA_1LB---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14203_10 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LD1LC_1RE0LB_0LF1RA_---0RD_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1RD1RC_1LE0RB_0RF1LA_---0LD_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14203_11 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LE0LD_1LB0RF_1RD0LA_0RD1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1RE0RD_1RB0LF_1LD0RA_0LD1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14203_12 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RE0RD_1RE0LC_1LA0RC_1LB0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RG_1LE0LD_1LE0RC_1RA0LC_1RB0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14203_13 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RG1RD_0LB0RE_0LF0RG_1LD---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14203_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0LF0LD_1LE0LC_1LA1LG_0RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0RF0RD_1RE0RC_1RA1RG_0LG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
