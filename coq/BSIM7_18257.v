(* BSIM7_18257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12433189558612 ops=22336072 p=8 *)
Lemma bsim_18257_00 : halts (TM_from_str "1RB1RE_1LC1RA_1RA0LD_1LC1LD_1RF0RB_---0RG_1RA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22336088). vm_cast_no_check (eq_refl (Some true)). Qed.
