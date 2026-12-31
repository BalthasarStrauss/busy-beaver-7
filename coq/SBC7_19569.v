(* SBC7_19569.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19569) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19569_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA1RG_1RF1RD_0RC1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19569_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LE0RB_1RF0LF_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19569_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RG_0LE---_1LF0LC_1RC0RA_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19569_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RG_0LE---_1LF0LC_1RF0RA_0LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19569_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD0LE_0LA1RE_0RF1LE_1RA0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19569_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD0LE_0LA1RE_0RF1LE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19569_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_1RD1RA_0LA1RE_0RF1LE_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19569_07 : ~halts (TM_from_str "1RB1LD_0RC0RC_0RD1RA_1LE0RG_0LF---_0LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LC_0LD1LA_1RE0LG_0RF---_0RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19569_08 : ~halts (TM_from_str "1RB1LD_0RC0RD_0LD0RE_1LE1LF_0LA1RB_0LG---_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_0RD0LE_1RE1RF_0RA1LB_0RG---_0LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19569_09 : ~halts (TM_from_str "1RB1LD_0RC0RD_0LD0RE_1LE1LF_0LA1RB_0LG---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_0RD0LE_1RE1RF_0RA1LB_0RG---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19569_10 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LA0RF_1LE1RE_0LA0LA_0RC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19569_11 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LC0LA_0RE0LA_1RB0LF_0LG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RC0RA_0LE0RA_1LB0RF_0RG---_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19569_12 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LC1LA_0LF1RE_1RC0RD_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RC1RA_0RF1LE_1LC0LD_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_19569_13 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD---_1LE1RG_1LA0RF_1RB0LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LD_1RD---_1RE1LG_1RA0LF_1LB0RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19569_14 : ~halts (TM_from_str "1RB1LD_0RC0RD_1LD1RA_0LA0RE_---0LF_1LG0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
