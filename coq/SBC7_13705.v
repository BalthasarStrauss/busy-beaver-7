(* SBC7_13705.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13705) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13705_00 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1LD_1RE1RB_0RF0LA_1RB---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13705_01 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1LD_1RE1RB_0RF0LA_1RB---_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13705_02 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RG1LD_1RE1RB_1RF0LA_0LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13705_03 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RB0RD_0LG1LE_0LF---_1LA1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_1LB0LD_0RG1RE_0RF---_1RA1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13705_04 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0LD_1LA0LD_1RB0RF_0RG---_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13705_05 : ~halts (TM_from_str "1RB0LD_1LC0RC_1RE0RD_1RG0LB_0RF0LF_1LB1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LC_1LE0LD_1LG0RB_0LF0RF_1RB1RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [1] [0;1;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_13705_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LA0LD_0LE0RG_1LF---_0RG1LB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0RA0RD_0RE0LG_1RF---_0LG1RB_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13705_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LE0RD_0RF1LC_1RF1LG_1RG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G D [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13705_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LF0RA_0RE1LG_1LC0RC_1LA0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0RF0LA_0LE1RG_1RC0LC_1RA0RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13705_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LF1LD_0LE0RG_1LF---_1LA0RA_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0RF1RD_0RE0LG_1RF---_1RA0LA_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13705_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LF1RD_0LF1LE_0RB1LB_1RE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0RF1LD_0RF1RE_0LB1RB_1LE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13705_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RA1LD_1LE0RF_1LA0LG_1RB1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LA1RD_1RE0LF_1RA0RG_1LB1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13705_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RE1LD_0LE0RG_0RB1LF_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_0LE1RD_0RE0LG_0LB1RF_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13705_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RE1RD_0RE0LC_1LF1RG_0LA---_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13705_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_0RE1RD_1LF1RC_1LA0RG_0LC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
