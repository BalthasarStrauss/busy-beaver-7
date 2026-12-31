(* SBC7_19576.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19576) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19576_00 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_1RG0RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19576_01 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_1RG0RB_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19576_02 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_1RG0RB_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19576_03 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_0LA0LB_1RF---_1RG0RB_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_19576_04 : ~halts (TM_from_str "1RB1LD_0RC1LD_1RD1RE_1LA0LA_1RC0RF_1LE0RG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [1;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19576_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RF_1LB0LA_0LF1RA_0RG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0RD1LF_1RB0RA_0RF1LA_0LG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19576_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_0LD1RF_1LB0LG_0LF1RA_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0RD1LF_1RB0RG_0RF1LA_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19576_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_0RD0RG_1LA1LF_0LG0LB_1LG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_0LD0LG_1RA1RF_0RG0RB_1RG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19576_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LC1RA_0LA0RE_0RF0LF_1LD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19576_09 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RE_0RF0LF_1LD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19576_10 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RG_---0RF_---0RB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19576_11 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RG_---0RF_---0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19576_12 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RG_---0RF_0LA0RB_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19576_13 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RG_---0RF_1LD0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19576_14 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RA_0LA0RG_---0RF_1LG0RB_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
