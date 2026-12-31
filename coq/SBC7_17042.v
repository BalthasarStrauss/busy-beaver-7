(* SBC7_17042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17042_00 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1LA0LB_---1LB_0LG0LA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1RA0RB_---1RB_0RG0RA_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17042_01 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD---_0LE1RG_1RF1LD_0LD0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_17042_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD---_0LE1RG_1RF1LD_0RA0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_03 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LF_0LA0RB_1LD---_0RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_04 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LF_0LA0RB_1LD---_0RG0RD_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17042_05 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RA_1RE---_0RF0LB_1RA0LG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17042_06 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB0LB_0LG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB0RB_0RG---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17042_07 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB1LD_0LG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB1RD_0RG---_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17042_08 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB1LD_0LG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB1RD_0RG---_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_09 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA1LA_0LB---_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA1RA_0RB---_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_10 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RA_0LA---_0LF---_0RC0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_11 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RA_0LA---_0LF---_0RC0RG_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_12 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RA_0LA---_0LF0RB_0LG0RE_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_13 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RA_0LA---_0LF0RG_0LG0RE_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17042_14 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RA_0LA---_0LF0RG_0LG0RE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
