(* SBC7_17191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17191_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1RE0LE_0LA0LG_0RB---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE0RD_1LE0RE_0RA0RG_0LB---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17191_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LF1LD_0RE0LG_1LC0RF_1RA0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RF1RD_0LE0RG_1RC0LF_1LA0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17191_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_0RF---_0LG0RE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17191_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_0RF---_0LG0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17191_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA---_0LD0RE_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17191_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA---_0LD0RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A E [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_17191_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LG0LD_0RE0LB_1RA0RE_0RD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17191_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RA1LD_1LE0LB_1RA0RC_---1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17191_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RC1RD_1RA1LE_0RA0LD_0LG---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17191_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LC_0RA1LE_1RE0LC_0RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17191_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RD1LD_0LB0RE_0RA0LB_0RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17191_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE0LD_1RA1LE_0RA0LG_0LE---_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17191_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LE0LF_1RA0RG_0RG0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17191_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA1LD_0RA1LE_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17191_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LA1LD_0RA1RF_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
