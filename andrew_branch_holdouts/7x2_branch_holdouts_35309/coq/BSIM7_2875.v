(* BSIM7_2875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26581532149 ops=26142473 p=12 *)
Lemma bsim_2875_00 : halts (TM_from_str "1RB1LA_1LC0RF_---1LD_0LE0LA_1RA1LG_0RD1RF_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26142489). vm_cast_no_check (eq_refl (Some true)). Qed.
