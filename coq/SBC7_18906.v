(* SBC7_18906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18906_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0RF0LB_1RG1RD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LB_1RB0LB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LB_1RB0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LB_1RB0RC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LE_1RB0RC_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18906_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LE_1RB0RC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18906_06 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1RF0LB_0LF1LA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_07 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1RF0LB_1LF0RE_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18906_08 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE0RE_1RF0LB_1LD---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_09 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE1LA_1RF0LB_0LD---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18906_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1LD_0LE---_0RF0LB_0LB0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18906_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LF1LD_1LE0RF_1LF---_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1RF1RD_1RE0LF_1RF---_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18906_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LF1LD_1LE0RF_1LF---_0LB0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1RF1RD_1RE0LF_1RF---_0RB0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18906_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_1RA1RD_1LE0LF_1RE0LD_1LA1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18906_14 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF0LD_1LE1RA_0LF0LB_1LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.
