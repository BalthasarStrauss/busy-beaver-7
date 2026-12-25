(* BSIM7_1181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468428026945 ops=22056722 p=12 *)
Lemma bsim_1181_00 : halts (TM_from_str "1RB0LD_1LC0RE_0RE1LD_0LC0LD_1RE0RF_1RG1RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22056738). vm_cast_no_check (eq_refl (Some true)). Qed.
