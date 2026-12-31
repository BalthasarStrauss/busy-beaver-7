(* SBC7_15799.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15799) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15799_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA---_0RD1RE_0RG0LF_0RD1LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15799_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0LD_1RB1LE_0LF0LB_0LG0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0RD_1LB1RE_0RF0RB_0RG0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15799_02 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0LD_1RB1LE_0LF0LB_1LG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0RD_1LB1RE_0RF0RB_1RG0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15799_03 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0LD_1RB1LE_0LF0LB_1LG0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0RD_1LB1RE_0RF0RB_1RG0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15799_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA1LF_0RG1LE_1LF---_1RB0LB_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA1RF_0LG1RE_1RF---_1LB0RB_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15799_05 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LC0RD_1LE1RF_0LA0RB_1RG1RC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15799_06 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LD0RF_1RA1RE_1LA0LE_1RG0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15799_07 : ~halts (TM_from_str "1RB1LD_1RC0RA_0RD0RE_0LE---_1LF1RG_1LB0LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_0LD0LE_0RE---_1RF1LG_1RB0RF_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15799_08 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA---_0RG0LE_0RF0LD_1LC0RD_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15799_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LB_0LE0LC_0LF0RF_1LB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RB_0RE0RC_0RF0LF_1RB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15799_10 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LC_0LE0LC_0LF0RA_1RG1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RC_0RE0RC_0RF0LA_1LG1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15799_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LC_0LF0LE_1LA---_0LG0RA_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RC_0RF0RE_1RA---_0RG0LA_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15799_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LC_0LF0LE_1LA---_0LG0RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RC_0RF0RE_1RA---_0RG0LG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15799_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LC_0LF1LE_0RC---_1LG0RA_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0RC_0RF1RE_0LC---_1RG0LA_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15799_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_0LE0LC_0LC0RA_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_0RE0RC_0RC0LA_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
