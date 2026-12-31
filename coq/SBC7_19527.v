(* SBC7_19527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19527_00 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RB1LD_1LE0LG_1LF0RF_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LB1RD_1RE0RG_1RF0LF_0LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101000 d1=101001 d1a=- *)
Lemma sbc7_19527_01 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LD_0LE0RG_1LF1LG_0LC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LD0RD_0RE0LG_1RF1RG_0RC0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C F [0] [0] [1;0;0] [0] [1;0;1;0;0;0] [1;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19527_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RF0LD_0LE0RG_1LF1RA_1RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LF0RD_0RE0LG_1RF1LA_1LD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19527_03 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF1LD_0RB---_1RF0LD_1LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19527_04 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF1LD_0RB---_1RF1LC_1LA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19527_05 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LG1LD_0RB---_1RG0LF_0RB0RA_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19527_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RA0LD_1RA0LF_1RA---_1LD0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LA0RD_1LA0RF_1LA---_1RD0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19527_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA---_1RF0LD_1RG0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_08 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA---_1RF0LG_1RG0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA---_1RF1LC_1RG0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_10 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA0RF_1RD0RG_0RB1LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19527_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA0RF_1RD1RB_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_12 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA0RF_1RD1RG_0RB1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_13 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RC0LD_1LA0RF_1RD1RG_0RB1LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19527_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_0RD0LD_1LA0LE_0LF1LG_0RA0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LE_0LD0RD_1RA0RE_0RF1RG_0LA0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
