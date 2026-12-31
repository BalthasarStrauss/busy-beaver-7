(* SBC7_19025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19025_00 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA1LD_0LB0LG_1RF1LE_0RD0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA1RD_0RB0RG_1LF1RE_0LD0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19025_01 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RE1LD_0LC0RB_0RF1LG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19025_02 : ~halts (TM_from_str "1RB0RE_1LC0LG_---0LD_1RE1RA_1RF0RF_1LB1RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19025_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LA1RD_1RB1LA_---1RF_1LD0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RA1LD_1LB1RA_---1LF_1RD0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19025_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_0LB1LD_0RF0RC_1RA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_0RB1RD_0LF0LC_1LA1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19025_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0RA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0LA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19025_06 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0RE_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0LE_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19025_07 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LE0LD_1LB---_1RF1LF_0RA0RE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_0RE0RD_1RB---_1LF1RF_0LA0LE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19025_08 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1RA0LD_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1LA0RD_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19025_09 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1RA0LF_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1LA0RF_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19025_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD1LC_1RA0LB_---0RF_1RA0LF_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD1RC_1LA0RB_---0LF_1LA0RF_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19025_11 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LE1LD_0LB0LC_0RF---_1LG1RA_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1RE1RD_0RB0RC_0LF---_1RG1LA_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19025_12 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_1LC0LB_1RF---_0RC1RC_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19025_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_1RA0LD_1LE1RF_0RD---_1LB1LG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RG_1LA0RD_1RE1LF_0LD---_1RB1RG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19025_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
