(* SBC7_20134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20134_00 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0LD_0RE1LB_1LB1RC_0RA1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20134_01 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0LD_0RE1LB_1LB1RC_0RA1LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20134_02 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0RB_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20134_03 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LF1RD_1LE---_0RG0LB_1RG0RB_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20134_04 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RF0RD_0LE---_0LF0RF_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20134_05 : ~halts (TM_from_str "1RB1RD_0LC0RB_1LF1LD_0RE0LG_1RA0LB_0LD1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LB_1RF1RD_0LE0RG_1LA0RB_0RD1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20134_06 : ~halts (TM_from_str "1RB1RD_0LC0RB_1LF1LD_0RE0LG_1RA0LB_1RA1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LB_1RF1RD_0LE0RG_1LA0RB_1LA1RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_20134_07 : ~halts (TM_from_str "1RB1RD_0LC0RE_0LE0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20134_08 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20134_09 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LD1RC_1RA0LE_0RF0LC_0LD1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20134_10 : ~halts (TM_from_str "1RB1RD_0LC0RE_1LD1RC_1RA0LE_1RF0RG_1RB0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20134_11 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_0RE0LD_1LB1RC_0RA1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20134_12 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_0RE1LB_1LB1RC_0RA1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20134_13 : ~halts (TM_from_str "1RB1RD_0LC0RG_0LA1RC_1LE---_1RG0LF_0RE1LB_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20134_14 : ~halts (TM_from_str "1RB1RD_0LC0RG_0LD1LB_1RE1RA_0RF---_0RA0RE_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.
