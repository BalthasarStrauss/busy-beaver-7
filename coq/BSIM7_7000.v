(* BSIM7_7000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47751266804866 ops=29855816 p=12 *)
Lemma bsim_7000_00 : halts (TM_from_str "1RB1LD_1LC---_0RD0LC_1LB1LE_1RF1LE_1RG0RE_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29855832). vm_cast_no_check (eq_refl (Some true)). Qed.
