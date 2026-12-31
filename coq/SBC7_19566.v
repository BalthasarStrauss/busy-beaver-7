(* SBC7_19566.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19566) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_00 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RE_1RB0LA_0RG0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_01 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RE_1RB0LG_---0RG_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_02 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RG_1RB0LA_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_03 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RG_1RB1LD_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_04 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RG_1RB1LD_---0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_05 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RG_1RB1RD_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_06 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LA1RG_1RB1RD_0RB0RF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_07 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD1RE_0LE1RG_1RB1LD_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19566_08 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0RD_1LE0RG_1LG0RF_---0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD0LD_1RE0LG_1RG0LF_---0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_09 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1RF_1LE0LE_0LA1RA_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0] [0] [0;0;1;0] [1;0;1;0] [0;1;1;0] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19566_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD0RF_0RE1LB_1LF1LE_0LA1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD0LF_0LE1RB_1RF1RE_0RA1LB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_19566_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD1RF_1LE---_1LB0LA_1RE0RA_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD1LF_1RE---_1RB0RA_1LE0LA_1RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19566_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0LB_1LE0RG_0LF---_0LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0RB_1RE0LG_0RF---_0RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19566_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0RG_1LE1RB_0LF---_1LA0LE_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0LG_1RE1LB_0RF---_1RA0RE_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19566_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0RG_1LE1RB_0LF---_1LA0LG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0LG_1RE1LB_0RF---_1RA0RG_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
