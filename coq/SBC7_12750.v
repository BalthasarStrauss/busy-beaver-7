(* SBC7_12750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12750_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE0LD_1RC---_1LF1LB_1LA1LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE0RD_1LC---_1RF1RB_1RA1RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12750_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RF1LD_1LE1RE_0RA1LB_0RA---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LF1RD_1RE1LE_0LA1RB_0LA---_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12750_02 : ~halts (TM_from_str "1RB0LB_0LC1LD_---1LA_1RF1RE_0LA1LB_0RE1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12750_03 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LB0RB_0RD0LA_0RF0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RB0LB_0LD0RA_0LF0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12750_04 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RF1RD_0RE0RG_1LE1RA_0RA1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12750_05 : ~halts (TM_from_str "1RB0LB_0LC1RB_1LE1LD_1LA0RE_1LG1RF_0RB1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LB_1RE1RD_1RA0LE_1RG1LF_0LB1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B D [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12750_06 : ~halts (TM_from_str "1RB0LB_0LC1RE_---1RD_1LD0LE_0RF1LF_0LG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12750_07 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_1LF1LA_0LG0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_1RF1RA_0RG0LG_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12750_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RD1RC_1LE0RA_0LF0RC_1LC1LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12750_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1LC_1RE1LB_0RA0RF_1RD1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1RC_1LE1RB_0LA0LF_1LD1LE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12750_10 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RG_1LE1RG_1RF0LC_1LF1LC_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LG_1RE1LG_1LF0RC_1RF1RC_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12750_11 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0LA_0RG0LF_1RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12750_12 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0RA_0RG0LF_1RC1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12750_13 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12750_14 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE1RG_0RF1LD_1LG0RB_0RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
