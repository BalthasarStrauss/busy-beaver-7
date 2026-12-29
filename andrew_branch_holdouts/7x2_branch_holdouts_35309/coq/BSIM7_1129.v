(* BSIM7_1129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367653040372 ops=2330380 p=12 *)
Lemma bsim_1129_00 : halts (TM_from_str "1RB0LG_1LC0LD_1RB1LC_0LA1LE_1RF1LB_0RD0RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
