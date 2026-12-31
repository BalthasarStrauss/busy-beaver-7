(* SBC7_15404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15404_00 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA1RF_0LA0LG_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA1LF_0RA0RG_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15404_01 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LF0RD_1LE0RG_1RB---_0LA0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RF0LD_1RE0LG_1LB---_0RA0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_02 : ~halts (TM_from_str "1RB1LC_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_03 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1RD_0RE0RB_1LC1RF_1RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1RD_0RE0RB_1LC1RF_1RG---_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_05 : ~halts (TM_from_str "1RB1LC_0LC0RD_0RD0LD_1LE1RF_0LF---_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15404_06 : ~halts (TM_from_str "1RB1LC_0LC0RD_0RF1RD_0RE0LF_1LC1RA_1LG0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15404_07 : ~halts (TM_from_str "1RB1LC_0LC0RD_0RG1RD_0RE0LG_1LF1RA_0LA---_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_08 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15404_09 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RD1LB_0RE0LG_1RA1RF_0RB1RD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15404_10 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RG0RD_1LE0RG_0LF---_1LB0LG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15404_11 : ~halts (TM_from_str "1RB1LC_0LC0RE_---1RD_1LE0LG_1RF0LD_1RD1RA_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15404_12 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA1LD_1RB0LF_0RF---_0RG0LE_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RA1RD_1LB0RF_0LF---_0LG0RE_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15404_13 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA1LD_1RB0LF_0RF---_0RG0LE_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RA1RD_1LB0RF_0LF---_0LG0RE_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_15404_14 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LA1LD_1RB0LF_0RF---_1LE0RG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LE_0RA1RD_1LB0RF_0LF---_1RE0LG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
