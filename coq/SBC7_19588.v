(* SBC7_19588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_00 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE1RA_1RF0LB_1LC0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19588_01 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RF1RD_0LB1LB_1LA0RC_0RA0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_1LF1LD_0RB1RB_1RA0LC_0LA0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_02 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0RA_0LE0RC_1RA0LA_1RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_03 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LG0RD_1RB1RE_1LA0RF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0RG0LD_1LB1LE_1RA0LF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_04 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LG0RD_1RB1RE_1LA0RF_0LA1LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_0RG0LD_1LB1LE_1RA0LF_0RA1RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=1001 d1a=01 *)
Lemma sbc7_19588_05 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LE0LD_0LB0LA_0RB1RE_1RA1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RE0RD_0RB0RA_0LB1LE_1LA1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;1;1] [0] [1;0;1;0] [1;0;0;1] [1;1;1;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_06 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LE1RA_1RC0RD_0RA0LB_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RE1LA_1LC0LD_0LA0RB_0RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_07 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LE1RA_1RC0RD_1RC0LB_0LG0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RE1LA_1LC0LD_1LC0RB_0RG0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_08 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LE1RA_1RC0RD_1RC0LB_0LG0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RE1LA_1LC0LD_1LC0RB_0RG0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_09 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LF1RA_1RC0RE_0RG0RD_1RC0LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RF1LA_1LC0LE_0LG0LD_1LC0RB_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_10 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LF1RA_1RC0RE_0RG0RD_1RC0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RF1LA_1LC0LE_0LG0LD_1LC0RB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19588_11 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LF1RA_1RC0RE_1RG0RD_1RC0LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RF1LA_1LC0LE_1LG0LD_1LC0RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_12 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19588_14 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1RB1RE_1LA0RF_0LA1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1LB1LE_1RA0LF_0RA1RB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
