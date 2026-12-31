(* SBC7_16862.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16862) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_16862_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1RG_1LF0RG_0RA1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16862_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_1RG0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_1LG0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16862_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_0LF1LE_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16862_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC0RB_0LF1LE_1RF1RG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16862_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE0LD_1LC1LF_0LF1LE_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16862_05 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1LA_0RA1LE_0LF0LC_1RB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1RA_0LA1RE_0RF0RC_1LB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16862_06 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1LA_0RE1LF_1RB1LG_0LE0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1RA_0LE1RF_1LB1RG_0RE0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16862_07 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1RB_0RA1LE_0LF0LG_0RG0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1LB_0LA1RE_0RF0RG_0LG0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16862_08 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1RB_0RA1LE_0LF0LG_1LD0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1LB_0LA1RE_0RF0RG_1RD0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16862_09 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LD1RB_0RA1LE_0LF0LG_1RD0LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LB_0RD1LB_0LA1RE_0RF0RG_1LD0RC_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16862_10 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE0RA_1RC1RB_---0LF_0LG1LA_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B A [0] [1] [0;0;1] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_16862_11 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE0RA_1RC1RB_---0LF_0LG1LA_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B A [0] [1] [0;0;1] [1] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16862_12 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RE0LD_1LA0RG_1RB1RF_1RC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16862_13 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RE0LD_1LA1LC_1RB1RF_1RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_16862_14 : ~halts (TM_from_str "1RB1RD_1LC0RC_---1LD_0RE0LG_0RA1RF_1RA0LF_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [0] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.
