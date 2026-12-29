(* BSIM7_1676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11440783170 ops=474744258 p=12 *)
Lemma bsim_1676_00 : halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_1RE0LD_1RG1LD_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 474744274). vm_cast_no_check (eq_refl (Some true)). Qed.
