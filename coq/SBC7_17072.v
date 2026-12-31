(* SBC7_17072.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17072) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17072_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0RD_0RF1LE_1RC1LG_1LB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0LD_0LF1RE_1LC1RG_1RB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17072_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE---_0LB0LF_1LG0RG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LE---_0RB0RF_1RG0LG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17072_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE---_0LB1LF_1LG0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LE---_0RB1RF_1RG0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17072_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RE---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_0LE---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17072_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LE---_0LB1LF_1RF0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1RE---_0RB1RF_1LF0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17072_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1RA---_0LB1LF_0RC0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1LA---_0RB1RF_0LC0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17072_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1RA---_0LB1LF_1RA0LG_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1RD_1LA---_0RB1RF_1LA0RG_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17072_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1RD_1LF1LE_0LB0LD_1LE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA1LD_1RF1RE_0RB0RD_1RE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17072_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_0LC0RB_1RA0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17072_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_1LC0RB_1RA0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17072_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_0RA1LF_1LC0RB_1RA0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17072_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_0LC0RF_0RG1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17072_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_0LC0RF_1RG1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17072_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_0LC0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_17072_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA1LB_0LG0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.
